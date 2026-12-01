import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2' });
/** one container shared by every crossing; embed returns null as its node */
export const shared = renderer.createFragment();
renderer.insert(shared, renderer.createElement('existing'), null);
renderer.embed = (context) => {
	state.connections.push({ kind: 'embed', context });
	state.open += 1;
	return { node: null, container: shared, destroy: () => void (state.open -= 1) };
};
export { state };
export default renderer;
