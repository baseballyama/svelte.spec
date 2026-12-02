<script>
	import { numbers } from './data.js';
	numbers.length = 0;
	numbers.push(1, 2);
	const local = [1, 2];
	function add() {
		numbers[numbers.length] = numbers.length + 1;
		local[local.length] = local.length + 1;
	}
	$: sum = numbers.reduce((t, n) => t + n, 0);
	$: localSum = local.reduce((t, n) => t + n, 0);
</script>

<p>{numbers.join('+')}={sum}</p>
<p>{local.join('+')}={localSum}</p>
<button on:click={add}>add</button>
