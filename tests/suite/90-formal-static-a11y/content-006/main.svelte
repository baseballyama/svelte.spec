<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<button inert={x}></button>
<button inert={x}> </button>
<button inert={x}>&nbsp;</button>
<button inert={x}>text</button>
<button inert={x}><img alt="x"></button>
<button inert={x}><img src="s" alt></button>
<button inert={x}><img src="s" title="t"></button>
<button inert={x}><span></span></button>
<button inert={x}><span>x</span></button>
<button inert={x}><span popover>x</span></button>
<button inert={x}><span popover></span></button>
<button inert={x}>{x}</button>
<button inert={x}><!-- c --></button>
<button inert={x}><selectedcontent></selectedcontent></button>
<button inert={x}><svelte:element this={tag}></svelte:element></button>
<button inert={x}><svelte:element this={tag}>x</svelte:element></button>
<button inert={x}>{#if x}a{/if}</button>
<button inert={x}>{@html x}</button>
<button inert={x}><i><b></b></i></button>
<button inert={x}><i><b>x</b></i></button>
