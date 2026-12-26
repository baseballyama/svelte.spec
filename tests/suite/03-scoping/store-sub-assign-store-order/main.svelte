<script>
	import { logged } from './store.js';
	const a = logged(1, 'a');
	const b = logged(10, 'b');
	let s = $state.raw(a);
</script>

<button
	onclick={() => {
		s = a;
		console.log(($s = ((s = b), 5)));
	}}>assign</button>
<button
	onclick={() => {
		s = a;
		console.log(($s += ((s = b), 2)));
	}}>compound</button>
<p>{$s}</p>
