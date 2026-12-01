<svelte:options customRenderer="./renderer.js" />
<script>
	let props = $state({ onclick: () => console.log('click'), onthing: () => console.log('thing'), onkeydowncapture: () => {} });
	export function update() { props = { onclick: () => console.log('click') }; }
</script>
<box {...props}></box>
