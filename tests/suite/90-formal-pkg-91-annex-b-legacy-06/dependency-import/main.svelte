<script>
	import { data } from './data.js';
	let a = 0;
	const t = () => {
		console.log('T', 0);
		return '';
	};
	$: console.log(1, data[0]);
	$: console.log(2, a);
	$: {
		data[1] = a;
		console.log(3, 0);
	}
</script>

<p>{t()}</p>
<i>{data[0]}</i>
<i>{data[1]}</i>
<button id="e0" on:click={() => {
	data[0]++;
}}>0</button>
<button id="e1" on:click={() => {
	a++;
}}>1</button>
<button id="e2" on:click={() => {
	data[1] = 8;
}}>2</button>
