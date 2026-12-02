<script>
	import { fromAction } from 'svelte/attachments';
	let tag = $state('div');

	function action(node) {
		console.log('create ' + node.tagName);
		return { destroy: () => console.log('destroy ' + node.tagName) };
	}
</script>

<button onclick={() => (tag = 'section')}>change</button>
<svelte:element this={tag} {@attach fromAction(action)}></svelte:element>
