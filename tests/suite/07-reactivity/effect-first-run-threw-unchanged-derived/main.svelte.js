let count = $state(1);
const positive = $derived(count > 0);

export const log = [];

export function start() {
	return $effect.root(() => {
		$effect(() => {
			log.push(positive);
			throw new Error('boom');
		});
	});
}

export function set(value) {
	count = value;
}
