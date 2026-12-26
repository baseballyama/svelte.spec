<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

<button onclick={onkeydown}>a</button>
<button onclick={window.onclick}>a</button>
<button onclick={onclick()}>a</button>
<button onclick={() => onclick}>a</button>
<button {on}>a</button>
<svelte:element this={'b'} {on}>a</svelte:element>
<button ONCLICK={ONCLICK}>a</button>
<Child {onclick} onkeydown={onkeydown} />
