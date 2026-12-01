import { createTestRenderer } from '../renderer.js';

const { renderer } = createTestRenderer({ tag: 'nested-root' });
export const other = createTestRenderer({ tag: 'named-root' }).renderer;
export default renderer;
