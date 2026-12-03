<script>
	import { fork } from 'svelte';

	let count = $state(0);
	let other = $state(0);
	let pending = null;

	$inspect(count).with((type, value) => console.log(type, value));
</script>

<button onclick={() => (pending = fork(() => count++))}>fork</button>
<button onclick={() => other++}>{other}</button>
<button onclick={() => pending.commit()}>commit</button>
