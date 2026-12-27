export const list = $state([{ v: 1 }]);

export function increment() {
	list[0].v += 1;
}
