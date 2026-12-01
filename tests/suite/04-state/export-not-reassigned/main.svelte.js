export const counter = $state({ count: 0 });
export let total = $state(0);
let list = $state([]);
export { list };

export function increment() {
	counter.count += 1;
	list.push(counter.count);
}
