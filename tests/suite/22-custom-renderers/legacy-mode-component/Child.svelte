<svelte:options customRenderer="./renderer.js" runes={false} />
<l><slot /><slot name="named" /><slot name="missing">fallback</slot></l>
