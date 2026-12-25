let a = $state(0);
let read;

export const set = (v) => (a = v);
export const get = () => read();

export const start = () =>
	$effect.root(() => {
		const d = $derived.by(() => {
			const n = a;
			if (n === 0) {
				$effect(() => () => {
					try {
						console.log('teardown ' + d);
					} catch (e) {
						console.log('teardown threw');
					}
				});
			}
			return n;
		});
		read = () => d;
	});
