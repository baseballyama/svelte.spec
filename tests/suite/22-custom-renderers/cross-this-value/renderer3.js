import { createTestRenderer } from './renderer.js';

const { renderer, state } = createTestRenderer({ name: 'r3' });
const embed = renderer.embed;
const host = renderer.host;
/** the this values with which embed and host were called */
export const calls = [];
// methods (not arrow functions) that observe their this value and use it
renderer.embed = function (context) {
	calls.push(['embed', this === renderer]);
	return embed.call(this, context);
};
renderer.host = function (context) {
	calls.push(['host', this === renderer]);
	return host.call(this, context);
};
export { state };
export default renderer;
