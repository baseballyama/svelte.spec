import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'other' });
export { state };
export default renderer;
