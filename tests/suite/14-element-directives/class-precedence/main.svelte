<script>
	let dynamic = $state('a b c');
</script>

<div class="a b c" class:a={false} class:d={true}></div>
<div class={dynamic} class:b={false} class:b2={true}></div>
<div class={{ x: true, y: false, z: true }} class:x={false} class:y={true}></div>
<div class={['p', ['q', { r: true }]]} class:q={false}></div>
<div class="a" class:a={true}></div>
