<script>
	import { fromAction } from 'svelte/attachments';
	let count = $state(0);
	function action(node, value) {
		console.log('action ' + value);
		return { destroy() {} };
	}
	function arg() {
		console.log('fn');
		return count;
	}
</script>

<button onclick={() => count++}>count</button>
<div {@attach fromAction(action, arg)}></div>
