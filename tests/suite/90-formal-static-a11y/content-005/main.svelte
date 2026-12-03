<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<button inert></button>
<button inert> </button>
<button inert>&nbsp;</button>
<button inert>text</button>
<button inert><img alt="x"></button>
<button inert><img src="s" alt></button>
<button inert><img src="s" title="t"></button>
<button inert><span></span></button>
<button inert><span>x</span></button>
<button inert><span popover>x</span></button>
<button inert><span popover></span></button>
<button inert>{x}</button>
<button inert><!-- c --></button>
<button inert><selectedcontent></selectedcontent></button>
<button inert><svelte:element this={tag}></svelte:element></button>
<button inert><svelte:element this={tag}>x</svelte:element></button>
<button inert>{#if x}a{/if}</button>
<button inert>{@html x}</button>
<button inert><i><b></b></i></button>
<button inert><i><b>x</b></i></button>
