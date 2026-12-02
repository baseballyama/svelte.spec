<script>
	import Child from './Child.svelte';

	await new Promise((r) => setTimeout(r));

	function createAttachment(value) {
		return () => {
			console.log(value);
		};
	}

	let attachment = $state('ready');
</script>

<div {@attach createAttachment(attachment)}></div>
<Child {@attach createAttachment(attachment)} />
