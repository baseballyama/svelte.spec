<script>
	import Wrapper from './Wrapper.svelte';
</script>

<div><p class="own">own</p></div>
<Wrapper><p class="passed">passed</p></Wrapper>

<style>
p { color: green; }
div p { color: red; }
</style>
