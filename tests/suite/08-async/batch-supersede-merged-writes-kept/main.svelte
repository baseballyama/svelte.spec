<script>
	import { settled } from 'svelte';

	let n = $state(0);
	let other = $state(0);
	const resolvers = [];

	function slow(value) {
		if (value === 0) return value;
		return new Promise((resolve) => resolvers.push(() => resolve(value)));
	}

	function first() {
		n++;
		other++;
		settled().then(() => console.log(`settled ${document.querySelector('p').textContent}`));
	}
</script>

<button onclick={first}>first</button>
<button onclick={() => n++}>second</button>
<button onclick={() => resolvers.shift()?.()}>shift</button>
<button onclick={() => resolvers.pop()?.()}>pop</button>

<p>{await slow(n)} {n} {other}</p>
