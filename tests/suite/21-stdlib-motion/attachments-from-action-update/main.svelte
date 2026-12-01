<script>
	import { fromAction } from 'svelte/attachments';
	let count = $state(0);
	let other = $state(0);
	function action(node, value) {
		console.log('action ' + value + ' ' + other);
		return {
			update(v) {
				console.log('update ' + v);
			}
		};
	}
</script>

<button onclick={() => count++}>count</button>
<button onclick={() => other++}>other</button>
<div {@attach fromAction(action, () => count)}></div>
