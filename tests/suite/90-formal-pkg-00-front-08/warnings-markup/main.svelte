<script module foo="a">
	import Old from './Old.svelte';

	export function make(target) {
		new Old({ target });
	}
</script>

<script>
	import lower from './Old.svelte';

	let { C, x } = $props();
	let count = $state(0);
	let plain = 1;
	const copy = count;

	function inner() {
		class A {}
		return new (class {})() && A;
	}

	function change() {
		plain = 2;
		count = 1;
		inner();
	}
</script>

<div is="x-y">a</div>
<button {onclick}>a</button>
<div a:b="c">a</div>
<div className="a">a</div>
<C a="{x}" />
<p>a&#x202a;b</p>
{#if x} {/if}
<div />
<lower></lower>
<button onclick={change}>a</button>
<svelte:component this={C} />
<svelte:element this="b">a</svelte:element>
{#if x}<svelte:self />{/if}
<slot></slot>
<!-- svelte-ignore foo_bar -->
<b>a</b>
<!-- svelte-ignore a11y-autofocus -->
<b>a</b>
<p>{plain} {copy}</p>
<form>{#if x}<form>a</form>{/if}</form>
<ul><li>a<li>b</li></ul>
