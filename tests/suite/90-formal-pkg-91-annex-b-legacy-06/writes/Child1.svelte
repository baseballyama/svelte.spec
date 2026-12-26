<script>
	import { s } from './stores.js';
	export let p;
	export let q;
	let n = 1;
	let a = 0;
	let o = { 0: 0 };
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: i = n;
	$: {
		a = n;
		p = n + 20;
		q = n + 30;
		o[0] = n;
		$s = n;
		i++;
	}
</script>

<p>{t()}</p>
<i>{a}</i>
<i>{p}</i>
<i>{q}</i>
<i>{o[0]}</i>
<i>{$s}</i>
<i>{i}</i>
<button id="e0" on:click={() => {
	n++;
}}>0</button>
