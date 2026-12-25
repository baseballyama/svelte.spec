import { out, watch } from './log.js';

let x0 = $state(0);
let x1 = $state(0);
watch(13);
out.push(1);
for await (const v of [2, 3, 4]) {
	x0 = v;
	out.push(x0);
	x1 = await (x1 + x0);
}
out.push(x1);
for await (const v of []) {
	x0 = v;
	out.push(5);
}
out.push(x0);
export default () => (x0 + x1);
