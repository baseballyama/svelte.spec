<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><section class="a"><section><p>t</p><div>{@html "<em></em>"}</div><section class="a">{@html "<em></em>"}</section></section>{#if on}{@html "<em></em>"}{:else}{@html "<em></em>"}{/if}</section><Child>{@html "<em></em>"}</Child><Child><p>t</p><i class="a">t</i><section class="a"><i>t</i></section></Child><i class="probe"></i>

<style>
	section > section > p {
		border-top-style: dotted;
	}
	section section p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
