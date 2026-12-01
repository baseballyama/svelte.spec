import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', tag: 'r2-root' });
export { state };
export default renderer;
