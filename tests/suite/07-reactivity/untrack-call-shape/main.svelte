<script>
	import { untrack } from 'svelte';
	let calls = 0;
	const result = untrack(function () {
		calls++;
		console.log('args ' + arguments.length);
	});
	const obj = { v: 1 };
	const same = untrack(() => obj);
	console.log('calls ' + calls + ' ' + String(result) + ' ' + (same === obj));
</script>
