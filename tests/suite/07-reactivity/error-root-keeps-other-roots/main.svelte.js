let trigger = $state(0);
let other = $state(0);

export const log = [];

export function start() {
	const first = $effect.root(() => {
		$effect.pre(() => {
			if (trigger === 1) {
				other = 1;
				throw new Error('boom');
			}
		});
	});

	const second = $effect.root(() => {
		$effect.pre(() => {
			log.push(other);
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
