import { out, watch } from './log.js';

const p0 = Promise.resolve(3);
const p1 = Promise.reject(7);
p1.catch(() => {});
let x0 = $state(0);
let x1 = $state(0);
watch(3);
x0 = await p0;
out.push(x0);
try {
	out.push(4);
	x0 = await p1;
	out.push(5);
} catch (e) {
	x1 = e;
	out.push(x1);
	x1 = await (x1 + 1);
	out.push(x1);
}
out.push(x0);
export default () => (x1);
