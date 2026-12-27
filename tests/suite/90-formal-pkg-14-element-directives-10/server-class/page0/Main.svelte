<svelte:options runes />
<script>
</script>

<div class:a={true} class:b={true} class:x&y={true} class:x<y={true} class:md:p-1={true} class:é={true}></div><div class:a={0} class:b={1} class:x&y={0} class:x<y={1} class:md:p-1={0} class:é={1}></div><div class:a={false} class:b={null} class:x&y={0} class:x<y={""} class:md:p-1={undefined} class:é={false}></div><div class:a={[]} class:b={"false"} class:c={{  }}></div><svelte:element this={"div"} class:a={true} class:b={false}></svelte:element><svelte:element this={"div"} class:a={false}></svelte:element>
