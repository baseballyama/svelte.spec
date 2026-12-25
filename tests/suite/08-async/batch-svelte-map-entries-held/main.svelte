<script>
	import { SvelteMap } from 'svelte/reactivity';
	const map = new SvelteMap([['a', 'A']]);
	let slow = $state(0);
	let other = $state(0);
	let resolve;

	function load(n) {
		return n === 0 ? 0 : new Promise((fulfil) => (resolve = () => fulfil(n)));
	}

	const shown = $derived(`${other}: ${[...map].map((e) => e.join('=')).join(' ')} ${map.size}`);

	function add() {
		slow += 1;
		map.set('a', 'A2');
		map.set('b', 'B');
	}
</script>

<i>{await load(slow)}</i>
<p>{shown}</p>
<button onclick={add}>add</button>
<button onclick={() => (other += 1)}>other</button>
<button onclick={() => resolve()}>resolve</button>
