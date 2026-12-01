import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2' });
export { state };
export default renderer;
