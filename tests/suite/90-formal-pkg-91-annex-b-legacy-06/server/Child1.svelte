<script>
	import { s } from './stores.js';
	export let p;
	const t = () => {
		console.log('T', 1);
		return '';
	};
	$: console.log(7, p + $$props.q);
	$: $s = 40;
	console.log(8, p);
</script>

<p>{t()}</p>
<i>{p}</i>
<i>{$s}</i>
