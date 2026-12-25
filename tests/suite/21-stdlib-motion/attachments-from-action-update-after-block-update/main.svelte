<script>
	import { fromAction } from 'svelte/attachments';

	let items = $state(['c', 'a', 'b']);

	$effect(() => {
		if (items[0] !== 'a') items = ['a', 'b', 'c'];
	});

	function rows(node) {
		return {
			update(next) {
				console.log(next.join('') + ' ' + node.textContent);
			}
		};
	}
</script>

<ul {@attach fromAction(rows, () => items)}>{#each items as item (item)}<li>{item}</li>{/each}</ul>
