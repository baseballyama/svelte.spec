// an action and an attachment that log their application and their teardown, with whether the
// element is still in the document at the teardown
export const act = (node, label) => {
	console.log(label);
	return { destroy: () => console.log('~' + label + (node.isConnected ? ' connected' : '')) };
};
export const att = (label) => (node) => {
	console.log(label);
	return () => console.log('~' + label + (node.isConnected ? ' connected' : ''));
};
