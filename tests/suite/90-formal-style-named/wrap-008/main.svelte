<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#if on}{#each [1,2] as _}t<i>t</i>{/each}{/if}<span class="c">t</span></Child><section><p class="a">t</p><p>t</p><div><div class="c">tt<div class="a">t</div></div>{#each [1] as _}tt{/each}</div></section><i class="probe"></i>

<style>
	p ~ div ~ .c {
		border-top-style: dotted;
	}
	p + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
