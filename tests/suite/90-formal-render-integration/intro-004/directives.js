// actions, attachments and a transition that log their calls; a teardown logs whether its
// element is still in the document, a transition whether its element is the one bound by bind:this
// an action or attachment dispatches a ping event (which does not bubble) during its setup
export const act = (node, label) => {
	console.log(label);
	node.dispatchEvent(new CustomEvent('ping'));
	return { destroy: () => console.log('~' + label + (node.isConnected ? ' connected' : '')) };
};
export const att = (label) => (node) => {
	console.log(label);
	node.dispatchEvent(new CustomEvent('ping'));
	return () => console.log('~' + label + (node.isConnected ? ' connected' : ''));
};
export const tr = (node, { label, ref }) => {
	console.log('in ' + label + (ref === null ? '' : ref() === node ? ' bound' : ' unbound'));
	return { duration: 0 };
};
