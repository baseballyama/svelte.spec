<script>
	import Child from './Child1.svelte';
	import { s, r } from './stores.js';
	let a = 1;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, $s);
	$: $r = a + 1;
	$: {
		$s = a;
		console.log(2, 0);
	}
</script>

<p>{t()}</p>
<i>{$s}</i>
<i>{$r}</i>
<button id="e2" on:click={() => {
	a++;
}}>2</button>
<button id="e4" on:click={() => {
	$r = 9;
}}>4</button>
<Child  />
