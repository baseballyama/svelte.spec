<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<button>&#x200B;</button>
<h2>&#x200B;</h2>
<button>x</button>
<h2>x</h2>
<button> . </button>
<h2> . </h2>
<button><!-- c --></button>
<h2><!-- c --></h2>
<button>{x}</button>
<h2>{x}</h2>
<button>{''}</button>
<h2>{''}</h2>
<button>{#if x}{/if}</button>
<h2>{#if x}{/if}</h2>
<button>{#each x as y}{/each}</button>
<h2>{#each x as y}{/each}</h2>
<button>{#await x}{/await}</button>
<h2>{#await x}{/await}</h2>
<button>{#key x}{/key}</button>
<h2>{#key x}{/key}</h2>
<button>{#snippet s()}{/snippet}</button>
<h2>{#snippet s()}{/snippet}</h2>
<button>{@render x()}</button>
<h2>{@render x()}</h2>
<button>{@html x}</button>
<h2>{@html x}</h2>
<button>{@debug x}</button>
<h2>{@debug x}</h2>
<button>{const c = 1}</button>
<h2>{const c = 1}</h2>
<button><Comp></Comp></button>
<h2><Comp></Comp></h2>
<button><svelte:boundary></svelte:boundary></button>
<h2><svelte:boundary></svelte:boundary></h2>
<button><b>x</b></button>
<h2><b>x</b></h2>
<button><b><i>x</i></b></button>
<h2><b><i>x</i></b></h2>
<button><b>{x}</b></button>
<h2><b>{x}</b></h2>
<button><b></b><i>x</i></button>
<h2><b></b><i>x</i></h2>
<button><template>x</template></button>
<h2><template>x</template></h2>
<button><style>b {}</style></button>
<h2><style>b {}</style></h2>
<button><script>x</script></button>
<h2><script>x</script></h2>
<button><textarea>{x}</textarea></button>
<h2><textarea>{x}</textarea></h2>
<button><svg><text>x</text></svg></button>
<h2><svg><text>x</text></svg></h2>
<button><svelte:element this={tag}>x</svelte:element></button>
<h2><svelte:element this={tag}>x</svelte:element></h2>
<button><b POPOVER>x</b></button>
<h2><b POPOVER>x</b></h2>
<button><b popover>x</b>y</button>
<h2><b popover>x</b>y</h2>
<button><img alt="a"></button>
<h2><img alt="a"></h2>
<button><img alt=""></button>
<h2><img alt=""></h2>
<button><img alt></button>
<h2><img alt></h2>
<button><img alt={x}></button>
<h2><img alt={x}></h2>
<button><b><img alt="a"></b></button>
<h2><b><img alt="a"></b></h2>
<button><selectedcontent></selectedcontent></button>
<h2><selectedcontent></selectedcontent></h2>
<button><b><selectedcontent></selectedcontent></b></button>
<h2><b><selectedcontent></selectedcontent></b></h2>
