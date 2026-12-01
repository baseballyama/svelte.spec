export function watch(counter) {
	return $effect.root(() => {
		$inspect(counter.value).with((type, value) => console.log(type, value));
	});
}

export class Counter {
	value = $state(0);
}
