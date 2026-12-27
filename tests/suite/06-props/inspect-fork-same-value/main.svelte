<script>
	import { fork } from 'svelte';

	let x = $state(0);

	$inspect(x).with((type, value) => console.log(type, value));

	function go() {
		const a = fork(() => (x = 1));
		const b = fork(() => (x = 1));
		a.commit();
		b.commit();
	}
</script>

<button onclick={go}>go</button>
<p>{x}</p>
