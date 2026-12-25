let a = $state(0);
let read;

export const set = (v) => (a = v);
export const get = () => read();

export const start = () => {
	const stop = $effect.root(() => {
		const d = $derived.by(() => {
			if (a === 0) return 'first';
			stop();
			return 'again ' + d;
		});
		read = () => d;
	});
};
