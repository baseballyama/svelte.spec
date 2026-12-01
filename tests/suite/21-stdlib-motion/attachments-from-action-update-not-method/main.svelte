<script>
	import { fromAction } from 'svelte/attachments';
	let count = $state(0);
	function action(node) {
		const result = {
			update(v) {
				console.log(['update', v, this === result]);
			}
		};
		return result;
	}
</script>

<button onclick={() => count++}>count</button>
<div {@attach fromAction(action, () => count)}></div>
