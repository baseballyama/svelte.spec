<script>
	let list = [[1]], y;
	// svelte-ignore unused-export-let
	export let x = 1;
	function f() {
		// svelte-ignore non-top-level-reactive-declaration
		$: y = 1;
	}
	f;
</script>
<!-- svelte-ignore avoid-is --><p is="a-b"></p>
<!-- svelte-ignore empty-block -->{#if y} {/if}
<!-- svelte-ignore invalid-html-attribute --><p className="d"></p>
<!-- svelte-ignore illegal-attribute-character --><p a:b="c"></p>
<!-- svelte-ignore a11y-structure --><div><figcaption>a</figcaption></div>
<!-- svelte-ignore invalid-rest-eachblock-binding -->{#each list as [...rest]}<input bind:value={rest[0]}>{/each}
