import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r2', host: false });
export { state };
export default renderer;
