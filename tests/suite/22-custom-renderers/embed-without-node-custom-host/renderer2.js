import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', host: false });
/** embed returns a connection without a node; with node: null for the second crossing */
let count = 0;
renderer.embed = (context) => {
	state.open += 1;
	const container = renderer.createFragment();
	state.connections.push({ kind: 'embed', context, container });
	const connection = { container, destroy: () => void (state.open -= 1) };
	if (count++ % 2 === 1) connection.node = null;
	return connection;
};
export { state };
export default renderer;
