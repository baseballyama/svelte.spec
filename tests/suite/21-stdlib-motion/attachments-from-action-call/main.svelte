<script>
	import { fromAction } from 'svelte/attachments';
	function action(...args) {
		console.log([args.length, args[0].tagName, args[1]]);
	}
</script>

<div {@attach fromAction(action, () => 'arg')}></div>
<span {@attach fromAction(action)}></span>
