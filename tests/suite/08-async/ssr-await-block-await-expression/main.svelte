{#await await Promise.resolve(1)}<i>pending</i>{:then v}<span>{v}</span>{/await}
<div>{#await await Promise.resolve(2) then v}<span>{v}</span>{/await}</div>
