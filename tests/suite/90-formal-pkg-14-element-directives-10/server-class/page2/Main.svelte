<svelte:options runes />
<script>
</script>

<div {...{ "class": "a b" }} class:b={false} class:c={true}></div><div class={"x"} {...{ "class": ["y", "z"] }} class:y={false}></div><div {...{ "class": "y" }} class={"x z"} class:z={false}></div><div {...{ "id": "i" }} class:z={false}></div>
