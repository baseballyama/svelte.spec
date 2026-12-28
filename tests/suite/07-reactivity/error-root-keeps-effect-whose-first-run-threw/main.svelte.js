let trigger = $state(0);
let other = $state(0);

export const log = [];

export function start() {
	let first_run = true;

	const first = $effect.root(() => {
		$effect.pre(() => {
			if (trigger === 1) {
				other = 1;
				throw new Error('boom');
			}
		});
	});

	const second = $effect.root(() => {
		$effect(() => {
			log.push(other);

			if (first_run) {
				first_run = false;
				throw new Error('first run');
			}
		});
	});

	return () => {
		first();
		second();
	};
}

export function fail() {
	trigger = 1;
}

export function set(value) {
	other = value;
}
