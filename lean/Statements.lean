import QGMelMain
import QGMelTest
/-! Prints the main statements and the axioms they use. -/
#check @QGMel.main
#check @QGMel.VGraph.faces_le
#check @QGMel.MirrorMelon.connected
#check @QGMel.Insertion.numFaces_eq
#check @QGMel.two_id_faces
#check @QGMel.two_swap_not_melon
#print axioms QGMel.main
#print axioms QGMel.VGraph.faces_le
#print axioms QGMel.MirrorMelon.connected
#print axioms QGMel.Insertion.numFaces_eq
#print axioms QGMel.two_id_faces
#print axioms QGMel.two_swap_not_melon
