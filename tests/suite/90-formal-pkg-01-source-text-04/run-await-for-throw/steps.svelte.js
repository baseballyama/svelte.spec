import { out, watch } from './log.js';

let x0 = $state(0);
let x1 = $state(0);
watch(5);
try {
	for await (const v of [1, 2, 3]) {
		x0 = v;
		out.push(x0);
		if (x1) {
			throw 9;
		} else {
			x1 = 1;
		}
	}
	out.push(5);
} catch (e) {
	x1 = e;
	out.push(x1);
}
out.push(x0);
export default () => (x1);
