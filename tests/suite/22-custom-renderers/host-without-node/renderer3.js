import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r3', embed: false });
const createText = renderer.createText;
renderer.createText = (data) => {
	state.trace.push('createText ' + JSON.stringify(data));
	return createText(data);
};
/** host returns a connection whose node is null */
renderer.host = (context) => {
	state.open += 1;
	const container = document.createElement('dom-container');
	state.connections.push({ kind: 'host', context, container });
	return { node: null, container, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;
