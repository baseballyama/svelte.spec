import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', embed: false });
const createText = renderer.createText;
renderer.createText = (data) => {
	state.trace.push('createText ' + JSON.stringify(data));
	return createText(data);
};
/** host returns a connection without a node property */
renderer.host = (context) => {
	state.open += 1;
	const container = document.createElement('dom-container');
	state.connections.push({ kind: 'host', context, container });
	return { container, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;
