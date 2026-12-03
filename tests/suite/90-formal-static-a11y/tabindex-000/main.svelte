<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div tabindex="0">x</div>
<div tabindex="1">x</div>
<div tabindex="-1">x</div>
<div tabindex=" 2 ">x</div>
<div tabindex="0x10">x</div>
<div tabindex="abc">x</div>
<div tabindex="">x</div>
<div tabindex="1.5">x</div>
<div tabindex="-0">x</div>
<div tabindex="Infinity">x</div>
<div tabindex="1e3">x</div>
<div tabindex="٣">x</div>
<div tabindex>x</div>
<div tabindex={x}>x</div>
<button tabindex="0">x</button>
<button tabindex="1">x</button>
<button tabindex="-1">x</button>
<button tabindex=" 2 ">x</button>
<button tabindex="0x10">x</button>
<button tabindex="abc">x</button>
<button tabindex="">x</button>
<button tabindex="1.5">x</button>
<button tabindex="-0">x</button>
<button tabindex="Infinity">x</button>
<button tabindex="1e3">x</button>
<button tabindex="٣">x</button>
<div role="button" tabindex="0">x</div>
<svelte:element this={tag} tabindex="0">x</svelte:element>
