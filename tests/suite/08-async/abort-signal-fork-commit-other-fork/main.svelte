<script>
	import { fork, getAbortSignal } from 'svelte';

	let a = $state(0);
	const d = $derived.by(() => {
		const n = a;
		getAbortSignal().onabort = () => console.log('abort ' + n);
		return n;
	});

	let two;
</script>

<button onclick={() => {
	fork(() => (a = 1));
	two = fork(() => (a = 2));
}}>fork</button>
<button onclick={() => two.commit()}>commit</button>

<p>{await d}</p>
