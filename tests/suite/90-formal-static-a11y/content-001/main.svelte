<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<button></button>
<button> </button>
<button>&nbsp;</button>
<button>text</button>
<button><img alt="x"></button>
<button><img src="s" alt></button>
<button><img src="s" title="t"></button>
<button><span></span></button>
<button><span>x</span></button>
<button><span popover>x</span></button>
<button><span popover></span></button>
<button>{x}</button>
<button><!-- c --></button>
<button><selectedcontent></selectedcontent></button>
<button><svelte:element this={tag}></svelte:element></button>
<button><svelte:element this={tag}>x</svelte:element></button>
<button>{#if x}a{/if}</button>
<button>{@html x}</button>
<button><i><b></b></i></button>
<button><i><b>x</b></i></button>
