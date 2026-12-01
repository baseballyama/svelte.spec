<script>
	import Child from './Child.svelte';
	function make(label) {
		console.log('evaluated ' + label);
		return () => console.log('called ' + label);
	}
</script>

<div {@attach make('element')}>content</div>
<Child {@attach make('component')} />
